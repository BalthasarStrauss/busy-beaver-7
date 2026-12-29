(* BSIM7_12987.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12987) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78311830443962 ops=24448133 p=10 *)
Lemma bsim_12987_00 : halts (TM_from_str "1RB0LA_0RC1RF_1RD0RE_1LE1RG_1LA0LE_1RB1LC_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24448149). vm_cast_no_check (eq_refl (Some true)). Qed.
