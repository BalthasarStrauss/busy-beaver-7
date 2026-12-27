(* BSIM7_7364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176979395 ops=21075849 p=12 *)
Lemma bsim_7364_00 : halts (TM_from_str "1RB0RD_1RC---_1LA0LG_1LE1RD_0LG1LF_1LE0LC_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075865). vm_cast_no_check (eq_refl (Some true)). Qed.
