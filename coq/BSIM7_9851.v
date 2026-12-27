(* BSIM7_9851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=214921288301422 ops=43129900 p=6 *)
Lemma bsim_9851_00 : halts (TM_from_str "1RB0LC_0LA1RC_1LD0RG_1LE0LB_1LF1LA_0RE---_1RF1RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43129916). vm_cast_no_check (eq_refl (Some true)). Qed.
