(* BSIM7_7868.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3444249336214066 ops=586440100 p=12 *)
Lemma bsim_7868_00 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA1RG_0LA1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 586440116). vm_cast_no_check (eq_refl (Some true)). Qed.
