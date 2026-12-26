(* BSIM7_1766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47480776472141 ops=25981782 p=12 *)
Lemma bsim_1766_00 : halts (TM_from_str "1RB0LE_1LC1RF_---1LD_1LE0LD_0LF0LC_0RG1LG_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25981798). vm_cast_no_check (eq_refl (Some true)). Qed.
