(* BSIM7_3403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152616973963 ops=30306849 p=12 *)
Lemma bsim_3403_00 : halts (TM_from_str "1RB1LA_1LA0LC_0LF1LD_1RE1LB_0RC0RE_1RB1LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30306865). vm_cast_no_check (eq_refl (Some true)). Qed.
