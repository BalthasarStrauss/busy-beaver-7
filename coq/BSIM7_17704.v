(* BSIM7_17704.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17704) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16681859715413 ops=20924981 p=12 *)
Lemma bsim_17704_00 : halts (TM_from_str "1RB1LE_0RC0RA_1LD0RF_1LA0RF_0LA1LE_1RG0LD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20924997). vm_cast_no_check (eq_refl (Some true)). Qed.
