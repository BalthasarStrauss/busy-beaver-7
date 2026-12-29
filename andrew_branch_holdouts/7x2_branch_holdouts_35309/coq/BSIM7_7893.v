(* BSIM7_7893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=501668463298 ops=738554566 p=4 *)
Lemma bsim_7893_00 : halts (TM_from_str "1RB0RA_1LC0RE_1LA1LD_0LB0LG_1LD1RF_0RE0RA_0LD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 738554582). vm_cast_no_check (eq_refl (Some true)). Qed.
