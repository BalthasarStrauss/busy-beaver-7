(* BSIM7_1224.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26183698164250 ops=20781184 p=10 *)
Lemma bsim_1224_00 : halts (TM_from_str "1RB1RE_1LC---_1LD1LC_1RA0LC_1LF0RF_1LD1RG_1LA1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20781200). vm_cast_no_check (eq_refl (Some true)). Qed.
