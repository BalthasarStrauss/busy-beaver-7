(* BSIM7_11268.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11268) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98876640713151 ops=46788053 p=12 *)
Lemma bsim_11268_00 : halts (TM_from_str "1RB0RD_1RC1RG_0RD0LC_1LE0RA_1LF0LE_1RD1RF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46788069). vm_cast_no_check (eq_refl (Some true)). Qed.
