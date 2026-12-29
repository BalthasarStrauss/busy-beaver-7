(* BSIM7_3581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1244859075 ops=31274786 p=11 *)
Lemma bsim_3581_00 : ~ halts (TM_from_str "1RB0LB_0RC0LE_1RD0LA_1LB0RE_0LA1RF_0RA1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 31274802). vm_cast_no_check (eq_refl (Some false)). Qed.
