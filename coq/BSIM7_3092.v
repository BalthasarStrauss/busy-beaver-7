(* BSIM7_3092.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3092) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=407274499230 ops=37030825 p=8 *)
Lemma bsim_3092_00 : halts (TM_from_str "1RB0LG_1LC0RC_0RD1LD_0RE1RF_1RB1RE_---1LA_0LA1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37030841). vm_cast_no_check (eq_refl (Some true)). Qed.
