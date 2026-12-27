(* BSIM7_3984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47660048055245 ops=31540781 p=12 *)
Lemma bsim_3984_00 : halts (TM_from_str "1RB---_0LC1LB_1LD1RD_1LE1RE_0RF0LB_0RA1RG_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31540797). vm_cast_no_check (eq_refl (Some true)). Qed.
