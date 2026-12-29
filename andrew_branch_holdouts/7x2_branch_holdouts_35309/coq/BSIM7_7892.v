(* BSIM7_7892.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96660425793 ops=720709583 p=12 *)
Lemma bsim_7892_00 : halts (TM_from_str "1RB0LD_0RC1LG_1LD0RB_0RE1LC_1LG1LF_1LE---_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 720709599). vm_cast_no_check (eq_refl (Some true)). Qed.
