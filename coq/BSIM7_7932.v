(* BSIM7_7932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60650968114051 ops=34286421 p=12 *)
Lemma bsim_7932_00 : halts (TM_from_str "1RB0RE_0LC0LD_---1LA_1LC0LE_1LF1RG_1LG1LB_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34286437). vm_cast_no_check (eq_refl (Some true)). Qed.
