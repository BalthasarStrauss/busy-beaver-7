(* BSIM7_17727.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913888683365 ops=22703988 p=12 *)
Lemma bsim_17727_00 : halts (TM_from_str "1RB0RG_1LC1RD_1LD0LC_1RE1RF_0RB1RE_0RA1LA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22704004). vm_cast_no_check (eq_refl (Some true)). Qed.
