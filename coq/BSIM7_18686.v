(* BSIM7_18686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78698959484377 ops=23973976 p=12 *)
Lemma bsim_18686_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_1RA0LD_---1RD_1RG0RA_1LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23973992). vm_cast_no_check (eq_refl (Some true)). Qed.
