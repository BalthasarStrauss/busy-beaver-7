(* BSIM7_6309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=259708671640 ops=28506954 p=12 *)
Lemma bsim_6309_00 : halts (TM_from_str "1RB1LG_1LC1LD_1LA0LB_1RA0RE_1RF1RD_1LB1RF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28506970). vm_cast_no_check (eq_refl (Some true)). Qed.
