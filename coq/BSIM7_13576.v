(* BSIM7_13576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1537131857690 ops=20008215 p=12 *)
Lemma bsim_13576_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA1RE_0LB1LC_1LG1LB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20008231). vm_cast_no_check (eq_refl (Some true)). Qed.
