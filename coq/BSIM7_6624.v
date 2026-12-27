(* BSIM7_6624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=182894848970204 ops=36692589 p=12 *)
Lemma bsim_6624_00 : halts (TM_from_str "1RB0LA_0LC1RD_---1LA_1RE0RG_0RF1LD_1LB1RB_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36692605). vm_cast_no_check (eq_refl (Some true)). Qed.
