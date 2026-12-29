(* BSIM7_4691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95893046133 ops=55979772 p=12 *)
Lemma bsim_4691_00 : halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF---_1RG1RF_1LE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55979788). vm_cast_no_check (eq_refl (Some true)). Qed.
