(* BSIM7_7535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284565293817 ops=23918800 p=6 *)
Lemma bsim_7535_00 : halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE0LF_0RD0LC_1LA0LG_0LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23918816). vm_cast_no_check (eq_refl (Some true)). Qed.
