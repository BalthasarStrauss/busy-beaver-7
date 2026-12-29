(* BSIM7_2577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11929929279226 ops=17839212 p=12 *)
Lemma bsim_2577_00 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_0LE0LD_0LF1LD_0RA1RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17839228). vm_cast_no_check (eq_refl (Some true)). Qed.
