(* BSIM7_3452.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3452) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150219323225018 ops=39364663 p=10 *)
Lemma bsim_3452_00 : halts (TM_from_str "1RB1LD_1RC0LA_1LA0RD_1RG1RE_---0LF_1RC0LF_1LA0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39364679). vm_cast_no_check (eq_refl (Some true)). Qed.
