(* BSIM7_8698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1309049108246 ops=40418133 p=9 *)
Lemma bsim_8698_00 : halts (TM_from_str "1RB1LD_1RC0RE_0LA0RA_1LB0LD_1RF1RG_1LG---_1RG1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 40418149). vm_cast_no_check (eq_refl (Some true)). Qed.
