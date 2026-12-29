(* BSIM7_13457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138956719792 ops=41922893 p=12 *)
Lemma bsim_13457_00 : halts (TM_from_str "1RB1RF_1LC0LD_0LD1LA_1RD0RE_1LB1RE_1LG0RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41922909). vm_cast_no_check (eq_refl (Some true)). Qed.
