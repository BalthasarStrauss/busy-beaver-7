(* BSIM7_5534.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18531638218196 ops=21609601 p=10 *)
Lemma bsim_5534_00 : halts (TM_from_str "1RB0RD_0RC1RD_1RD1RA_1RE0LE_1LF0RG_0LF1LA_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21609617). vm_cast_no_check (eq_refl (Some true)). Qed.
