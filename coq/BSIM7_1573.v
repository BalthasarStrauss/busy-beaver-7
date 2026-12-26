(* BSIM7_1573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26720588891112 ops=24621197 p=8 *)
Lemma bsim_1573_00 : halts (TM_from_str "1RB1LG_0RC1RF_1RD0LA_0RE1RG_1LF1RA_1RA---_0LA0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24621213). vm_cast_no_check (eq_refl (Some true)). Qed.
