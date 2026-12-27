(* BSIM7_2511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19154025512748 ops=34488160 p=12 *)
Lemma bsim_2511_00 : halts (TM_from_str "1RB1RG_1RC0LF_0LD1LF_1LE1LD_0LA1LC_---1RG_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34488176). vm_cast_no_check (eq_refl (Some true)). Qed.
