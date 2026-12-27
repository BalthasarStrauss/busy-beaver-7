(* BSIM7_9628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63926506454236 ops=25822016 p=12 *)
Lemma bsim_9628_00 : halts (TM_from_str "1RB1RB_1LC0RC_0RG1RD_1LE1RD_1RG0LF_1LE1LD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25822032). vm_cast_no_check (eq_refl (Some true)). Qed.
