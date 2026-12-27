(* BSIM7_5706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102464771037820 ops=36265968 p=12 *)
Lemma bsim_5706_00 : halts (TM_from_str "1RB---_1LC0LA_1LD0LB_0LE1LB_1LF1LC_1RG0RF_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36265984). vm_cast_no_check (eq_refl (Some true)). Qed.
