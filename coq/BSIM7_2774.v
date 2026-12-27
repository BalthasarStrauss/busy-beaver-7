(* BSIM7_2774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19154025512286 ops=34037704 p=12 *)
Lemma bsim_2774_00 : halts (TM_from_str "1RB1RG_1RC0LA_0LD1LA_---1LE_1LF1LE_1LA1LC_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34037720). vm_cast_no_check (eq_refl (Some true)). Qed.
