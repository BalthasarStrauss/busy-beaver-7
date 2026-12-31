(* BSIM7_18032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18299905138 ops=21558890 p=7 *)
Lemma bsim_18032_00 : halts (TM_from_str "1RB1LD_1LC0RE_0LF0RA_1LA0LG_0RB1LF_1RB---_0LB1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21558906). vm_cast_no_check (eq_refl (Some true)). Qed.
