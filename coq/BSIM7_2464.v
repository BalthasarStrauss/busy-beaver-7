(* BSIM7_2464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34955673095 ops=34037591 p=12 *)
Lemma bsim_2464_00 : halts (TM_from_str "1RB0LF_0RC1LC_1LD0RF_1LE0LC_0LA1LC_1LG0RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34037607). vm_cast_no_check (eq_refl (Some true)). Qed.
