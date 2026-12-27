(* BSIM7_8985.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14372304026075 ops=41304310 p=12 *)
Lemma bsim_8985_00 : halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA0RG_1LC1LF_1LC0RA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41304326). vm_cast_no_check (eq_refl (Some true)). Qed.
