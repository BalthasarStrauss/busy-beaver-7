(* BSIM7_1753.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61672370226 ops=25854835 p=10 *)
Lemma bsim_1753_00 : halts (TM_from_str "1RB1LF_1LC1LE_1RF0LD_1LA1LD_0RA1RE_1RC1LG_---0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25854851). vm_cast_no_check (eq_refl (Some true)). Qed.
