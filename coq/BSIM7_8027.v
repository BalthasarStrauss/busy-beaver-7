(* BSIM7_8027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70238253948332 ops=25277501 p=10 *)
Lemma bsim_8027_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RD_0RE0LE_1LA1RF_1RG---_0LA1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25277517). vm_cast_no_check (eq_refl (Some true)). Qed.
