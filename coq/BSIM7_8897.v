(* BSIM7_8897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159103907935786 ops=40971308 p=12 *)
Lemma bsim_8897_00 : halts (TM_from_str "1RB1LE_1RC0RA_1RD0LC_0RE1RG_1LF1RE_1LC0RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40971324). vm_cast_no_check (eq_refl (Some true)). Qed.
