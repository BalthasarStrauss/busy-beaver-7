(* BSIM7_10898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97204381797907 ops=45929515 p=6 *)
Lemma bsim_10898_00 : halts (TM_from_str "1RB1LE_0RC1RB_1RD0RA_0LE0LC_0LG1LF_1LG---_0LA0LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45929531). vm_cast_no_check (eq_refl (Some true)). Qed.
