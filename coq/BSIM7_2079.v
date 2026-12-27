(* BSIM7_2079.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2079) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101319474508474 ops=29745105 p=12 *)
Lemma bsim_2079_00 : halts (TM_from_str "1RB1LE_0RC0RF_1RD1RE_1LA1LD_1LA1RG_1RB0RD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29745121). vm_cast_no_check (eq_refl (Some true)). Qed.
