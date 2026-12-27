(* BSIM7_7831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65700507170 ops=31973236 p=12 *)
Lemma bsim_7831_00 : halts (TM_from_str "1RB0LG_0RC0RA_1LD0LD_1LE1RA_1RF1LD_---1RE_1RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31973252). vm_cast_no_check (eq_refl (Some true)). Qed.
