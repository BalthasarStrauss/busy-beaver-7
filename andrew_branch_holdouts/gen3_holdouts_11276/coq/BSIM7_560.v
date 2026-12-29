(* BSIM7_560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28000395320 ops=18289829 p=12 *)
Lemma bsim_560_00 : halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1LD_1LG1RB_---1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18289845). vm_cast_no_check (eq_refl (Some true)). Qed.
