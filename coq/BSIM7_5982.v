(* BSIM7_5982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6415938716852 ops=30215987 p=12 *)
Lemma bsim_5982_00 : halts (TM_from_str "1RB0RF_1LC0RE_1LA0LD_0LB0LB_1RF1RE_1RA0LG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30216003). vm_cast_no_check (eq_refl (Some true)). Qed.
