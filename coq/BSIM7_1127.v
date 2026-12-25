(* BSIM7_1127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26490683326 ops=21302383 p=12 *)
Lemma bsim_1127_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LE1LD_1RB1RE_1LF1LA_0RG1LC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21302399). vm_cast_no_check (eq_refl (Some true)). Qed.
