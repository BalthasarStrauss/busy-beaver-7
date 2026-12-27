(* BSIM7_6937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25010290172813 ops=20926138 p=12 *)
Lemma bsim_6937_00 : halts (TM_from_str "1RB1RD_1RC0RE_0LD0RA_1LG1RE_1RF---_1LC1RB_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20926154). vm_cast_no_check (eq_refl (Some true)). Qed.
