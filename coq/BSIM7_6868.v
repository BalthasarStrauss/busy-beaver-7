(* BSIM7_6868.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773890379761 ops=29471573 p=12 *)
Lemma bsim_6868_00 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LG_1LE0RF_0LA0LE_0LA1RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
