(* BSIM7_6805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89060583415788 ops=22666308 p=12 *)
Lemma bsim_6805_00 : halts (TM_from_str "1RB0LB_0RC0RB_1LD0RF_0LE0LC_0LF0LD_1RA0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22666324). vm_cast_no_check (eq_refl (Some true)). Qed.
