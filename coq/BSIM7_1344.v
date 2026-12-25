(* BSIM7_1344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913874418454 ops=22307804 p=12 *)
Lemma bsim_1344_00 : halts (TM_from_str "1RB1LD_1RC---_1LA0RF_0LA1RE_0LG0LA_0RD1RF_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307820). vm_cast_no_check (eq_refl (Some true)). Qed.
