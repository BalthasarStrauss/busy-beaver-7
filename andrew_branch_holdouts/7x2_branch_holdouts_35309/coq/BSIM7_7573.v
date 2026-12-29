(* BSIM7_7573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055912135959746 ops=385773992 p=12 *)
Lemma bsim_7573_00 : halts (TM_from_str "1RB0LF_1LC1RE_0RD0LC_0LB1LE_0RA0RG_1RD---_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385774008). vm_cast_no_check (eq_refl (Some true)). Qed.
