(* BSIM7_8338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55659771882665 ops=39125534 p=8 *)
Lemma bsim_8338_00 : halts (TM_from_str "1RB1LG_1LC1RE_0RG0LD_1LA0RB_1LF1RE_---1RD_1LE0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.
