(* BSIM7_13684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38249805897577 ops=20274816 p=10 *)
Lemma bsim_13684_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LD1RD_1RF1LE_1LA1RA_0RG---_0RE1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20274832). vm_cast_no_check (eq_refl (Some true)). Qed.
