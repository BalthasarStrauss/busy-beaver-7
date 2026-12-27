(* BSIM7_9073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62219595807120 ops=21600322 p=12 *)
Lemma bsim_9073_00 : halts (TM_from_str "1RB0RG_1RC0RE_1LC1RD_0RC0LE_1LD1LF_1RA0LF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21600338). vm_cast_no_check (eq_refl (Some true)). Qed.
