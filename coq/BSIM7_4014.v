(* BSIM7_4014.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4014) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11862512949626 ops=20435042 p=12 *)
Lemma bsim_4014_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LD1LC_1LE0LD_0LF0RD_1LA0LG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20435058). vm_cast_no_check (eq_refl (Some true)). Qed.
