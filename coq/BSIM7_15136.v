(* BSIM7_15136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10600002658008 ops=23527449 p=7 *)
Lemma bsim_15136_00 : halts (TM_from_str "1RB1RD_1RC0LD_1LD1LC_1RF1LE_0LC0LE_---1RG_0RA0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23527465). vm_cast_no_check (eq_refl (Some true)). Qed.
