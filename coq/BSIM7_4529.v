(* BSIM7_4529.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40551773172085 ops=22022118 p=12 *)
Lemma bsim_4529_00 : halts (TM_from_str "1RB1LD_0LC0LF_1RF1RD_1RE1RG_0RC1RA_1LG0LA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22022134). vm_cast_no_check (eq_refl (Some true)). Qed.
