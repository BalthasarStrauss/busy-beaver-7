(* BSIM7_15634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82810844059384 ops=26936316 p=12 *)
Lemma bsim_15634_00 : halts (TM_from_str "1RB1RG_0RC0LD_1RD0RE_1LE1RA_0RF0LE_0LD0LA_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26936332). vm_cast_no_check (eq_refl (Some true)). Qed.
