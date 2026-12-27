(* BSIM7_8969.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8969) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146359975038 ops=41220797 p=12 *)
Lemma bsim_8969_00 : halts (TM_from_str "1RB1LA_1RC1LF_1RD1RF_1LE0RE_1LG1LC_---1RG_0LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41220813). vm_cast_no_check (eq_refl (Some true)). Qed.
