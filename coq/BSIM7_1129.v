(* BSIM7_1129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44410423834919 ops=21462933 p=12 *)
Lemma bsim_1129_00 : halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LA0RG_1LA0LA_1RB1LD_1LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21462949). vm_cast_no_check (eq_refl (Some true)). Qed.
