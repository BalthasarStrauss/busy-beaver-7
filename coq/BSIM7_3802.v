(* BSIM7_3802.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3802) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907574908153 ops=23901508 p=4 *)
Lemma bsim_3802_00 : halts (TM_from_str "1RB0RE_1LC1RG_1RD1LD_1RA0LC_1RF1LF_1RD0LE_1LF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23901524). vm_cast_no_check (eq_refl (Some true)). Qed.
