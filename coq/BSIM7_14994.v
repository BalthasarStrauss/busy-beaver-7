(* BSIM7_14994.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14994) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54175820843 ops=26164531 p=12 *)
Lemma bsim_14994_00 : halts (TM_from_str "1RB0RD_1LC1RA_0LE1LD_1LA1LC_1RF1LA_0RF0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164547). vm_cast_no_check (eq_refl (Some true)). Qed.
