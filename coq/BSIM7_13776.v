(* BSIM7_13776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=223543536374 ops=20076601 p=11 *)
Lemma bsim_13776_00 : halts (TM_from_str "1RB0LC_1LA0RF_0LD1RE_1RA0LG_1LB0LB_1RE1RB_1LE---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 20076617). vm_cast_no_check (eq_refl (Some true)). Qed.
