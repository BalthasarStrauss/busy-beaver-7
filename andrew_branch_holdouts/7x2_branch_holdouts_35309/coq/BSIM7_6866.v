(* BSIM7_6866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19767138761 ops=224568429 p=12 *)
Lemma bsim_6866_00 : halts (TM_from_str "1RB1LF_1LC0RD_1LA1LD_1LE0RA_0LB1LG_1LA0LC_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 224568445). vm_cast_no_check (eq_refl (Some true)). Qed.
