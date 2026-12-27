(* BSIM7_5437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516776 ops=31509899 p=7 *)
Lemma bsim_5437_00 : halts (TM_from_str "1RB0LF_1LC1RD_1LA0RC_0RE1LC_0LC0LC_0LD1LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31509915). vm_cast_no_check (eq_refl (Some true)). Qed.
