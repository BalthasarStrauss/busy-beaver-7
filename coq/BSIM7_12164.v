(* BSIM7_12164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117687571371 ops=31109829 p=12 *)
Lemma bsim_12164_00 : halts (TM_from_str "1RB1LC_0LC1RA_---0LD_1LE1RG_0LF1RE_1LA1LB_0RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31109845). vm_cast_no_check (eq_refl (Some true)). Qed.
